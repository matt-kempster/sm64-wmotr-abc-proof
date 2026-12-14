# A prepared box-star pickup at +306.0458984375

**A prepared JP replay completes nim’s T11 launch and collects the box star at +306.0458984375 on the launch update.** A second preparation starts one update earlier and works one binary32 speed step higher. Both use the unchanged [delayed continuation](../lower-t11/finishes.csv) with A held across entry. nim identified T11. Kieran made the high-speed and T11 reference recordings.

## Where the two preparations differ

The [verifier](verify.py) reuses the [lower-speed study](../lower-t11/README.md) through the separate prepared reflection sequence at tick 25. This preserves the camera and action history. These tests supply Mario state inside the level. Reaching either approach from normal PSS entry using only controller input is open.

1. **Two updates.** At tick 25 set X = 1511.658935546875, Z = −5709.74462890625, signed speed = +308.045928955078125 and yaw = −14480. Hold the stick neutral twice. Mario reaches the pair on the fourth quarter of the second update at **+306.045928955078125**. Reducing the initial speed by a single binary32 step (0.000030517578125) sends his X to 919.0001220703125, where only 1034 pushes.
2. **One update.** Start from the completed first update of the preceding test. Supply the position (993.00006103515625, −2369.000244140625, −5614.00048828125), floor 1510, floor height equal to Y, speed +307.0458984375 and yaw −14480. A single neutral update now reaches the pair on the **first** quarter. The game gives Mario speed +306.0458984375 and X/Z velocity (−300.960968017578125, +55.557003021240234375). The verifier checks both components against the rounded products using the game's sine table. Reducing the supplied speed by one binary32 step sends X to 919.00006103515625, missing 903.

In both successful runs the upper query sees (919, −2309.000244140625, −5600.34033203125). Walls 903 and 1034 leave Mario at X = 919.06658935546875 and Z = −5597.623046875. He lands on 1033 two updates later. The box reacts 62 updates after the pair and spawns its own star at 71. Mario uses that exact child at 174 in action 0x1904.

## How a slower contact can fail

At the same supplied one-update position, yaw −14496 and initial speed +306.9595947265625 give the pair at **+305.9595947265625**. The pushes leave Mario at X = 918.96881103515625 and Z = −5597.55810546875. On the next update **all 65,536 raw stick choices** with inherited A and no other buttons give just one push from 903 and leave Mario airborne over the death floor. This checks one update at one state. Different buttons, positions or later recoveries remain open.

Even the preceding quarter matters. A separate two-update setup at X = 1511.6585693359375, Z = −5709.74267578125, speed +308.045654296875 and yaw −14480 aims at exactly X = 993 and Z = −5614 on quarter three. Walls 1037 and 1038 already push there, preventing the hoped-for direct final step.

The [Rocq facing-table proof](../../docs/t11-facing.md) gives exact minima for this one-update position in the direct-step model. The slower test attains the threshold for both contacts. The successful test attains the threshold when the two pushes must also leave X ≥ 919. The actual pickup is replay evidence. The global minimum for a launch or pickup remains open.

## Reproduce

Use the [guide’s PowerShell variables](../../docs/guide.md) from the workspace root.

```powershell
& $python -B "$pss/instrumentation/contact-306/verify.py" $movie --all-sticks
```

Omit `--all-sticks` to use neutral stick alone on the slower contact. Both pickups and both adjacent-speed tests run in either mode.
