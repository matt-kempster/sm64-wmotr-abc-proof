# How fast can each PSS charge get?

**[Controller follow-up](turn1187.md)** The [new pin entry](../instrumentation/pin-access/README.md) gets both pushes at +118.177994 for one update. The [mixed-contact test](../instrumentation/pillar-alternatives/README.md) finds at most five consecutive quarters in the +273–274 band on either post under its assumptions. We still have no controller entry into the [other three holds](../instrumentation/bend-access/README.md). The maxima below retain their original scope.

**The usual pillar hold runs out at +272.877533.** Spending more time there cannot supply the +303 needed for the [specific 30-update flight to T11](timer-routes.md). Rory Coughlan’s corner can hold considerably more. The problem there is getting in and leaving in the right direction. The lower rails already have controller departures above 400 in magnitude, moving backward.

There are three different questions here. How fast can the wall still hold Mario? Which speeds does he actually reach from a given start? How much of that speed survives when he lets go? A local maximum answers only the question and conditions in its row. **The fastest possible speed across all PSS controller histories is open.** Speeds below are displayed to six decimal places. The certificates use the underlying single-precision values.

## Upper arch and Rory’s pin

| Braking spot | Start | Further braking updates | Exact last speed passing the local test | Next speed fails | Evidence in the game |
| --- | ---: | ---: | ---: | ---: | --- |
| [Left pillar, floor 1220](../instrumentation/fast-reset/rory-arch.md) | +74.918625 | 1,568 | **+272.800262** | +272.926453 | Controller, airborne at +273.629425 |
| [Right pillar, floor 1541](../instrumentation/fast-reset/right-inside.md) | +74.990440 | 1,568 | **+272.872070** | +272.998260 | Controller, airborne at +273.701141 |
| [Rory’s pin](rory-pin.md), original yaw −24075 | +295.799988 | 835 | **+401.168793** | +401.294983 | Prepared position |
| Same pin, yaw −24128 | +295.799988 | 848 | **+402.809265** | +402.935455 | Prepared position |
| Same pin, any final yaw | +295.799988 | 972 | **+418.456848** at −24544 | +418.583038 | Prepared position and heading |

**Why the last digit matters.** On this slope one update first subtracts the rounded braking drag of about 0.4 and then adds about 0.526195. The result skips over some speeds. [BrakePeaks](../proofs/BrakePeaks.v) checks the selected calls and expressions in the generated JP and US code, the mesh grades and the rounded recurrence. [ChargeMax](../proofs/ChargeMax.v) proves that the sequence keeps increasing on the ordinary positive branch above drag through 512. It checks the final contact witness and excludes every later qualifying update in that domain, even if we grant access to the earlier ones. This proves maxima for the local tests. The replays separately check that the recorded starts actually hold that long.

**Pillars.** The usual lower-body reset puts Mario at X 1480 or 2251, Z −1644. [PillarSpeed](../proofs/PillarSpeed.v) allows every direction in both games’ 4,096-entry tables. For an undisturbed proposed quarter-step, both radius-24 plane tests can pass at exactly +272.877532958984375. The next representable speed, +272.8775634765625, and all higher finite speeds fail. The right controller line gets within 0.005463 of the ceiling. The extra speed on pressing B comes on the release update. Both arch runs use Kieran’s opening from the ordinary PSS window warp after castle setup and work with A inherited or released throughout.

**Rory’s pin.** This is the 894/1050 corner 1,142 units farther down the road. [PinSpeed](../proofs/PinSpeed.v) starts within X [1479.6, 1480.05] and Z [−2786.7, −2785.95] on the 1541 grade. It checks a paired radius-50 contact, the corresponding push and then a paired radius-24 contact. Both proposals must stay in X [1350, 1456.1] and Z [−2950, −2809.9]. For speeds from 0 through 512 the result is **strictly below +418.581** for any heading, even with a different entry speed. At −24075 the bound is below +401.25 and at −24128 below +402.934. The witnesses use X 1480, Z −2786. Changes to the contact order or intervening corrections require a separate analysis. Neither corner test by itself establishes height, triangle membership or a way to reach the starting point.

**The fastest hold was a poor exit.** In the [prepared pickup tests](rory-pin.md), the fastest successful pre-B reading was +316.242798 after 162 braking updates. B with stick (−127, −61) gave +305.221619 airborne. Faster late launches can hit a wall before the bounce. We still need controller access to a compatible pin from PSS entry.

The earlier +422.286 estimate asked only about reaching the radius-50 pair after a radius-24 reset. The tighter proof also requires the following radius-24 pair to work.

## Floor 868 and three more braking corners

On [floor 868](../braking-speed/access-and-transfer.md) the prepared straight run starts at +35, X −4054.149902, Z 3263.5, yaw +32176. With no lateral correction, **+612.208862 is the maximum after a fully supported update**. All four projected quarter-steps remain inside for 118 updates. On update 119 the speed reaches **+617.100464** and the third quarter-step leaves triangle 868. The proof checks the integer-projected floor triangle at each step. It does not say which surface catches Mario, that the prepared braking entry is reachable or that another path cannot last longer.

| [Paired walls](brake-holds.md) | Support | Checked fixed-grade portion of the calculator run | Strict ceiling for the paired contacts |
| --- | --- | --- | --- |
| 828 and 829 | 826, 830 | 826 at yaw +24832, +278.651886 to **+380.175323** in 128 updates | <386 |
| 840 and 852 | 851, 855 | 855 at yaw +7152, +280.121490 to **+380.988647** in 205 updates | <399.6 |
| 1155 and 1195 | 1466 | Yaw −25552, +190.458420 to **+378.825409** in 254 updates | <383 |
| 1155 and 1195 | 1458, 1467 | Other grades | <395 |

[BrakePeaks](../proofs/BrakePeaks.v) proves the largest speed over each listed fixed-length portion. The first two start after 100 and 162 updates of the +200 [calculator runs](brake_hold.py), respectively. [BendSpeed](../proofs/BendSpeed.v) independently bounds two consecutive paired lower contacts at any heading. Both walls push from the same proposed point on the inward side of the corner. The model allows offsets down to −24.05 and up to 0.02 discrepancy on each axis in the motion to the next proposal. These bounds leave a gap above the examples. We have no controller entry to these three charges.

[The calculator check](brake_peaks.py) replays the three fixed portions and compares their initial and final speeds to the Rocq words. It checks the modeled contacts and the motion inequalities on 2,345 pairs of successive quarter-steps using exact fractions. The largest per-axis discrepancy was 0.001108 rounded up, inside the 0.02 allowance. Run `python -B brake_peaks.py` in this directory. This checks the calculator examples only.

## Lower rails

The following results hold for **one choice of stick from each specific JP return**. They maximize the magnitude of the signed speed calculation. The larger reading in each row leaves Mario grounded with a horizontal velocity of about 90 in the replay.

| Recorded landing | Largest magnitude, stick (−7, −128) | Largest magnitude passing the edge test | Stick for the edge | JP result |
| --- | ---: | ---: | --- | --- |
| 982, sample 3583 | −401.121643 | **−401.120728** | (8, −128) | Freefall after two quarter-steps |
| 1131, sample 1986 | −401.377930 | **−401.375183** | (−9, −121) | Freefall after four quarter-steps |

[LowerPeaks](../proofs/LowerPeaks.v) covers all 65,536 raw stick pairs with no other button change. It uses all 4,096 direction bins at full strength and enumerates the smaller offsets at partial strength. The edge test asks whether the projected X leaves the starting triangle by the indicated quarter-step, with front resets to Z −1828 and no sideways correction. The theorem concerns this test and the speed field before the late cap. [The JP check](../instrumentation/charge-conditions/peaks.py) replays both choices per rail with A up, checks the landing state bit for bit and verifies the actual actions. The [982 release also works with inherited A](../instrumentation/east-charge/README.md). The separate [inherited-A west route](../hsg/README.md) reaches −401.168152.

For a broader class of returns with at most 1 sideways speed, [ChargeLimit](charging-limit.md) gives magnitude below 401.126 on 982 and 401.406 on 1131 under its stated conditions. The [other backward loops](speed.md) on 981, 1220 and 1541 have conditional arithmetic limits between 201.125214 and 201.404541 in the small sideways range. The same floor can support a different movement action with a different limit.

The looser arithmetic limits in the [ten-floor inventory](speed.md) allow up to 8 lateral speed at the slide calculation itself. On 1133, 1408 and 1409 those limits are 404.059204, 404.053711 and 402.632263 respectively. They allow velocities that the preceding air return might never generate. For example, on 1408 no integer X fits both the floor and front spans at the tested Z. Those numbers give no extra controller departure.

## What to work on

For nim’s T11, the lower rails offer the most speed we can already reach and leave with controller inputs. The next question is how to keep that speed through a turn into [steerable airborne butt slide](return303.md). For Rory’s route, first target the prepared +305 launch window. Another minute of holding the arch at the same reset cannot reach it.

## Verification

All six proofs feed [pss_speed_boundary](../proofs/MainTheorem.v). The generated-code checks, local motion arguments and JP controller replays have separate scopes. None establishes a complete controller-only box-star pickup.

Run from the PSS proof directory in Ubuntu.

```sh
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 \
  PSS.Proofs.MainTheorem pss_speed_boundary \
  PSS.Proofs.BrakePeaks brake_peaks_checked \
  PSS.Proofs.PillarSpeed pillar_speed_checked \
  PSS.Proofs.PinSpeed pin_speed_checked \
  PSS.Proofs.ChargeMax charge_max_checked \
  PSS.Proofs.BendSpeed bend_speed_checked \
  PSS.Proofs.LowerPeaks lower_peaks_checked
```
