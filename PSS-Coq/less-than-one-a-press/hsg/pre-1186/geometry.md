# Eight reflections from the upper road to nim’s T11 spot

In a prepared test, both the US game and Wafel JP produce the requested **−343.845001 speed and −11826 yaw** one update before 1186. Mario reaches (2099.40796, −2172.70264, −4649.20996), 49.43 units away from the previous target. Both approaches end the reflection at exactly (2201.80371, −2187.51758, −4786.43408) in the JP replay. Matching the previous pre-bounce coordinates exactly is unnecessary for this line.

## Reproducing the approach

Use Kieran’s speed-buildup recording through sample 2011 for the decelerating action. At that sample supply position (2225, −1936.918212890625, −2729.605712890625), signed speed +360.845001220703125 and facing yaw −19498. The JP verifier sets floor 1541 and its height to match this placement. The US replay lets the game refresh the floor as movement begins. Both give the same measured movement from the first update. Use neutral controls for 27 updates, then stick (−127, −127) for one update. All buttons stay released.

| Update after placement | Stock US sample | Result | Signed speed |
| ---: | ---: | --- | ---: |
| 3 | 2014 | Left rail 1050 | −357.845 |
| 6 | 2017 | Right rail 890 | +354.845 |
| 9 | 2020 | Left rail 1048 | −351.845 |
| 12 | 2023 | Right rail 1183 | +348.845 |
| 15 | 2026 | Left rail 1044 sets yaw −11826 | −345.845 |
| 17 | 2028 | One update before 1186 at yaw −11826, velocity (+311.72839, −145.10268) | −343.845 |
| 18 | 2029 | Wall 1186 | +342.845 |
| 21 | 2032 | Wall 1041 | −339.845 |
| 24 | 2035 | Wall 1189 | +336.845 |
| 27 | 2038 | Upper query hits 903 then 1034 in quarter-step four. Mario enters freefall. | +333.845 |
| 28 | 2039 | Freefall landing on the slide | +333.988 |

Wall numbers in the table refer to the fourth upper wall query in each reflection update. Some earlier quarter-steps contact a neighboring triangle. The stock US observer recorded through the last movie sample, 2173. The emulator wrapper timed out waiting for exit after the trace was complete. The [stock US trace](geometry-us.csv) retains the inspected interval and wall vertices. The [JP replay](geometry-replay.py) checks all 28 position, speed, facing and action observations against the stock trace. Pass a movie with the original first 2011 inputs and add `--grid` to repeat the sensitivity checks.

## How precisely must Mario enter?

The JP checks vary a single starting value per trial. They count the three specified walls at updates 18, 21 and 24, the consecutive T11 pushes and freefall on update 27, and the landing on update 28. The following successful values apply only to the tested grid with the other starting values and controls fixed.

| Quantity varied | Range checked | Scheduled wall contacts | T11 and landing | Values that succeeded |
| --- | --- | ---: | ---: | --- |
| Yaw | ±300, step 1 | 547 of 601 | 3 | −19499, −19498, −19497 |
| Signed speed | ±3.5, step 0.01 | 701 of 701 | 6 | +360.795 through +360.845 |
| Z offset | ±50, step 0.1 | 1,001 of 1,001 | 9 | 0 through +0.8 |
| X offset | ±50, step 0.1 | 874 of 1,001 | 503 | −0.2 through +50 |

The three named wall contacts alone are a weak test. Their timing survived all 701 speed trials. Only six reached both T11 faces with the specified follow-up. [Grid results](geometry-grid.csv)

## Where could the speed come from?

This prepared start is 12,955.62 horizontal units from Kieran’s back-wall position (−6892.19336, 6475). While Mario stays in the first-person decelerating action on very slippery ground, speed magnitude falls by one per update and a reflection reverses its sign. A hypothetical launch at magnitude 384.845 would have 24 updates before 360.845, summing to 8,936.28 units of nominal travel. Even 34 updates sum to only 12,829.73. With no net extra distance from wall pushes and no intervening acceleration, straight-line travel to this particular starting position would take at least 35 updates and a launch magnitude of at least 395.845. Kieran’s actual magnitude at the back wall was 384.082. This conditional estimate concerns the eight-reflection approach. A shorter route to 1186 could join it later.

The [normal-entry upper-rail test](../upper-charge/README.md) now reaches the charging spot on floor 1541, 1,112.76 horizontal units away, builds to about 201 speed and reaches the position above within 0.008 units. Mario arrives in a stomach slide at −87.556. Supplying first-person mode, deceleration, speed and facing there yields all eight reflections and a held-A box-star pickup. Generating those conditions through controller inputs remains open. nim identified T11. Kieran developed the reference finish and speed-buildup recordings.
