# Break the box, climb to 982, then fly through T11?

**The T11 flight can collect the star left by the rollout. Two controller connections are still missing.** The east climb comes alongside rail 981 in a stomach slide. We need a way to grab the rail and reach the charging edge on 982. Even after supplying the one action that lets Mario grab it, we still need to turn that backward speed into a westward slide at nim’s T11.

**The [west climb](west-rhythm.md) now peaks 18.309 units above the charging position on 982.** The approach is on the opposite wall. The best east-wall return among 1,008 tested descents is 80.027 units below that charging position. In [Kieran’s original US T11 recording](../rail-entry/README.md), Mario enters nim’s overlap at +333.845001. This is a benchmark for that approach, separate from gaining access to 982.

These are two separate JP Wafel experiments with inherited A. Neither is a continuous 0.5× solution. Kieran supplied the original files and opening inputs. nim found T11. BBMaths suggested working backward from a pickup volume.

## What changes when the star is waiting?

The [first visit](two-visits.md) breaks the box at sample 4245. Its own child appears at 4254 and is tangible at 4356 at (−6385, −4165, 5770). The timed star plays no part. Heights below are Mario’s feet, with a 160-unit body and a deck at −4484.

| Test | Intact box | Waiting star |
| --- | ---: | ---: |
| Bottom of object hitbox | −4210 | −4165 |
| Lowest feet for direct overlap | −4370 with an appropriate attack | −4325 in an eligible action |
| Lowest start for the low ground-pound setup | −4424 (60 above deck) | −4435 (49 above deck) |

The waiting hitbox starts **45 higher**. The 11-unit saving comes from timing. A low attack on the intact box has to break it soon enough for the star to appear. The already exposed star can use all 110 units of ground-pound startup lift. [PickupWindows](../proofs/PickupWindows.v) gives the conditions. A flight can also touch the exposed star without pressing Z at all.

The horizontal center distance must be strictly below 117. The direct vertical interval is [−4325, −4115]. [ReturnT11.touch](../proofs/ReturnT11.v) verifies a sufficient inner cuboid with X [−6487, −6283], that same Y interval and Z [5713, 5827]. All six successful flights below were inside it on +59. This is a geometric contact test. The replays separately check the live object, its identity and the pickup. The ordinary second rollout comes within 0.484 horizontally at Y −4356, still 31 too low. [Its ordinary exits](two-visits.md#can-the-rollout-turn-into-a-ground-pound) cannot turn that height into a ground pound.

## Can the climb reach the charger?

At sample 6569 the stomach-slide branch reaches floor 1409 at (−5882.458496, −3984.289063, −2232.359619), forward speed +2.814839, vertical speed zero and facing +16099. The box is already gone.

* With the actual action, **all 65,536** raw stick pairs with A held alone leave Mario stomach sliding on 1409 one poll later. Another 2,560 comparisons using ten sticks, every combination of B, Z, R and the four C buttons, and either held or released A keep the slide and the above-slide flag. The [unchanged replay](../instrumentation/fast-reset/t11-rail-unchanged.csv) never grabs 981 or reaches 982 with the recorded follow-up.
* Change **only the action** at 6569 to freefall. Keep position, velocity, camera, flags, timers and objects. Now 27,087 sticks grab rail 981 and 38,449 land on 1409. Stick (67, 31) grabs at (−5822.545410, −3881.033203, −2228.388428), just 1/2048 unit east of the earlier rail setup. The existing [charge inputs](../instrumentation/east-ledge/sticks.csv) work from there.

| Sample in the [conditional replay](../instrumentation/fast-reset/t11-rail-supplied.csv) | Observation |
| ---: | --- |
| 6570 | Ledge grab on 981 |
| 6608 | Backward stomach slide on 981 |
| 6637–6638 | First freefall and landing on 982 |
| 8721 / 8751 / 8921 | Signed speeds −306.203 / −310.242 / −333.140 |
| 9425 | After 1,394 returns to 982, speed −401.113770 at (−5741.994629, −3925.243164, −1828). Actual Z velocity is +401.113739. |

The same star stayed tangible through the charge and recorded exit. [ReturnT11.road](../proofs/ReturnT11.v) checks both JP and US static support from 6569 for four consecutive ground quarters. If the corrected integer queries move by at most 9 in X and 94 in Z per quarter and select an admitted highest-priority floor, there is always slippery support and no ordinary drop exceeding 100. The step bounds are hypotheses. An earlier departure, an interruption or a path outside that corridor remains open.

## Can the charge feed T11?

The [return comparison](../instrumentation/fast-reset/t11_return_search.py) starts from the conditional grab. Each continuation runs for up to 160 polls. The three sets overlap.

| Change | Compared | Reached Z < 0 at signed speed ≤ −190 after poll 18 | Returned to 1510 or 1033, or collected |
| --- | ---: | ---: | ---: |
| Earlier releases above 300 magnitude and the final release, same exit controls | 376 | 1 | 0 |
| Steering, action and turnaround timing at the final release | 605 | 179 | 0 |
| Final sticks passing the first airborne Z test, same remaining controls | 1,310 | 127 | 0 |

For the last row we checked every raw stick on the last grounded poll. 34,984 missed freefall and 29,242 more remained below Z −1428 after the recorded first air input. We followed all 1,310 others. The return-floor test uses Z < 0 after poll 25. No tested continuation produced the T11 wall pair there.

On the recorded return, 90 polls after release, Mario passes floor 1509 at +316.737518 and yaw +8508, 239.806 units from the 1510 landing in 3D. He is decelerating eastward. The closest of the 605 variants to the airborne target comes within 83.819 units, still decelerating at +282.976 and yaw +14494. A large speed magnitude alone does not supply the direction or action.

Flying straight from 982 to the waiting star would also need help. [ReturnT11.direct](../proofs/ReturnT11.v) assumes the recorded release height and Z, zero initial vertical speed, ordinary gravity, two units of height slack and no new lift. For direct touch there are at most 14 full moves, requiring over 1,713 extra Z units beyond 412 per move. For the low pound start there are at most 16 moves and over 889 extra units. The 412 reference is an explicit allowance, not a global speed limit. A rebound or another source of height changes the calculation.

## Can the T11 finish take that same waiting star?

**Yes, from a supplied entry.** The [replay](../instrumentation/fast-reset/t11_waiting.py) uses a separate branch of the uphill climb. It keeps the actual waiting child and camera. It supplies Mario’s movement once, plans the sticks, then independently replays those fixed inputs from the same start. No fresh A, B or Z is needed during the flight.

| State in the sample-6704 example | X | Y | Z | Forward speed | Facing |
| --- | ---: | ---: | ---: | ---: | ---: |
| Supplied airborne butt slide, timer 12, bounce unused, vertical speed −48 | 1596.456177 | −2270.000244 | −5740.785645 | +310.340485 | −14216 |
| Two neutral polls later, fresh butt slide on 1510 | 993.000122 | −2369.000244 | −5614.000488 | +307.640472 | −14216 |
| +0, launch through walls 903 and 1034 | 919.113342 | −2369.000244 | −5597.670410 | +306.148102 | −14470 |
| +3, second launch after landing on 1033 | 410.377014 | −2401.511963 | −5706.280273 | +302.023682 | −13790 |
| +59, freefall after the 1585 rebound | −6454.072266 | −4281.563965 | 5763.970215 | +239.771606 | +1248 |

Facing and stored slide yaw are both −14216 at the supplied start. The first launch stick matters. The original (9, 60) slides onto 1511 on each of the three return cameras. Re-aiming for the new camera works. For sample 6704 use (−46, −42). Mario bounces on 1585 at +38, enters freefall by +52 and overlaps the waiting star 69.335 units from center on +59. The following update confirms collection of that child.

Three descent starts after samples 4410, 6400 and 6704 collected. Three more starts after 6400, 6698 and 6704 supplied a grounded slide on 1510 at (993.000061, −2369.000244, −5614.000488), with speed field +311.25, slide components (−305.860229, +57.672249) and facing and stored yaw −14490. Neutral input launches at **+305.98699951171875**. All three collected on +60 too. This is the [minimum for a specific direct launch](t11-minimum.md) with clearance and corrected X ≥ 919. Other entries and the unrestricted minimum remain open. None of the six controls from the unchanged climb collected with those same inputs.

[All six flights and raw sticks](../instrumentation/fast-reset/t11-waiting.csv) · [Offline cuboids](t11-cuboids.html#visits) · [Separate intact-box tests](twin-replay.md)

## Reproduce the comparison

From the workspace root with the existing JP Wafel runtime and movie, run the following. The first two commands compare against the committed traces. The last writes the larger search tables to the local project build directory.

```powershell
$p = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press'
$f = "$p/instrumentation/fast-reset"
$jp = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$movie = 'build/pss-tyler/into1044/fast44.m64'
& $jp -B "$f/t11_rail.py" $movie --sweep
& $jp -B "$f/t11_waiting.py" $movie
& $jp -B "$f/t11_return_search.py" $movie --all-sticks
```

The Rocq boundary is `PSS.Proofs.ReturnT11.return_t11_checked`, included in `PSS.Proofs.MainTheorem.pss_speed_boundary`. It covers the static ground queries, conditional flight limits and pickup geometry. Controller history, the freefall intervention and game-object behavior are replay evidence.
