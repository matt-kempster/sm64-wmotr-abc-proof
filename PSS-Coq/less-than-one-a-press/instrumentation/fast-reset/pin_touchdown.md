# Landing on the approach to Rory’s pin

**The last air step can reach the exact spot. The action after it is the catch.** In the [calculator](pin_touchdown.cpp), Mario lands at X 1460, Z −2782 on floor 1220 with speed +301.6285400390625 and yaw −24368. Those are the six motion fields of [Approach B](../../docs/pin-last-wall.md) once we include Y −1942.206298828125. A regular freefall landing gives him a landing action. Approach B needs him already braking for the next movement.

## One neutral stick, four updates

Supply X 2172.696533203125, Y −1863, Z −2097.17578125, speed +307.028564453125, vertical speed −20 and yaw −24368 in freefall. Leave the stick centered without any new button presses. The calculation uses ordinary air drag and gravity. No wall redirects the flight.

| Air quarters completed | X | Y | Z | Speed | Vertical | Gap to 1541 |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 2172.696533 | −1863 | −2097.175781 | +307.028564 | −20 | 10.860474 |
| 4 | 1952.282227 | −1883 | −2308.969727 | +305.678558 | −24 | 11.912964 |
| 8 | 1732.841309 | −1907 | −2519.829102 | +304.328552 | −28 | 8.965454 |
| 12 | 1514.373535 | −1935 | −2729.752930 | +302.978546 | −32 | 1.918213 |

On quarter 13 the intended Y is −1943. Mario crosses the floor as he reaches X 1460 and Z −2782. The final Y comes from 1220. Holding the other starting values fixed, the calculator tried every binary32 Y in [−1876, −1850]. Exactly 22,216 consecutive values from −1864.9180908203125 through −1862.206298828125 gave the same landing at the same time.

If we **supply a change to braking** at that point, the next 43 updates contain 172 paired contacts. The final X, Y, Z, speed, yaw and floor match the pre-B motion of the earlier +288 setup exactly. The test does not perform that action change in the game. The older [grounded departure bound](rory-origin.md#could-we-simply-fall-into-the-working-setup) also excludes reaching this particular starting state by the straight westward fall it covers. The initial X is above 2150 and the vertical speed calls for five ordinary gravity updates from rest.

## Preserve sideways motion on landing

It is possible to keep **+10 sideways speed on the last update** without missing the landing. Start again at Y −1863, speed +307.028564453125, facing −24368 and vertical speed −20. Center the first three updates. On the fourth use full magnitude at an intended yaw of +16384 relative to facing. That is a direction in the air calculation. Converting it to a pad input depends on the camera.

| Starting X | Starting Z | Last gap above 1541 | Touchdown on 1220 |
|---:|---:|---:|---|
| 2174.4287109375 | −2098.978515625 | 2.117676 | (1460, −1942.206299, −2782) |
| 2178.4287109375 | −2102.978515625 | 2.516846 | (1464, −1942.605347, −2786) |

Both reach +301.6285400390625 on the first quarter of the fourth update. At the second target, holding the sideways intention for **all** four updates works from (2199.214844, −1875.605347, −2124.610352) with the same initial horizontal speed but vertical speed −16.

## Could the flight be shorter?

For each desired touchdown quarter from 1 through 16, I ran the position and speed additions backward, then checked the result forward with the wall and terrain queries. I kept heading −24368 and tried 4,097 constant intentions per quarter count, neutral plus one full-strength direction per sine-table bin. Starting Y was chosen to make the intended last step meet the target height exactly. The earlier neutral example uses a different Y.

| Starting vertical speed | Exact matches to Approach B | Earliest sampled touchdown |
|---:|---:|---:|
| −12 | 0 | None |
| −16 | 2,287 | Quarter 13 |
| −20 | 31,360 | Quarter 5 |

At −16, there were 635 matches on quarter 13, 1,200 on 14 and 452 on 15. The westernmost of the 635 starts at (2174.28003, −1875.2063, −2111.03418), just **0.0509033 units above the road**, at +301.388672 with the stick aimed 3632 yaw units relative to facing. It needs a way to arrive with that downward speed.

The westernmost exact match on quarter 13 at −20 starts at X 2149.26196. Although that is just below 2150, the five-update case of the earlier [support and displacement estimates](../../proofs/RoryApproach.v) gives a tighter bound. A fall from rest loses 40 height over those updates. At this height even allowing ±100, the starting support ends by X 2378. With at least 180 westward per update and at most 600 eastward correction in total, the endpoint must have X ≤ 2378 − 5 × 180 + 600 = 2078. This still excludes that particular approach.

Keeping the older [prepared freefall](../../docs/rory-pin.md#skip-braking-by-landing-directly) starting position and speed instead, 2,661 of 4,097 constant intentions landed within 16 quarters without a wall. The closest missed Approach B by 12.83434 horizontal units. The original successful inputs follow the camera and have a different target.

## Landing where the brake would end

To avoid relying on an immediate brake, I aimed directly for the pre-B motion after the 43 updates. For a 14-quarter flight beginning at vertical speed −16, 203 of the 4,097 inverses reached the exact target in the forward calculation. One starts at (2257.0813, −1868.60535, −2045.03003), only **0.0667725** above 1541. Initial speed is +306.494415. With full strength at relative yaw +1200, the result is (1479.979858, −1942.605347, −2786.167725), +307.054718, yaw −24368, floor 1541. That is still a landing action. A launch and pickup must be checked separately. A second comparison with the published **rounded** +307.180878 freefall landing coordinates at X 1480.003, Z −2786.195 gave 193 such matches on quarter 14.

Every start is supplied. The grid keeps one rounded inverse per intention and duration, so an inverse that fails can have a nearby successful start. The scan rejects any wall contact and any potentially blocking static ceiling. It assumes an ordinary freefall without wind, changes of action, objects or water. Constant intended directions may require camera-dependent pad inputs. There was no emulator run.

## Can the existing controller lines feed these flights?

The [prefix check](pin_prefix.cpp) uses two separate evidence sets. It asks about the **first drop** at Y ≥ −2024 with positive speed of at least +290. The height and speed are screening choices. Counts include repeated histories.

| Evidence | First drops | High enough | Also fast enough | Also westward | Fast and downhill at that height |
|---|---:|---:|---:|---:|---:|
| 22 [pin return](pinReturn.md) rows plus 10 [approach](rory_approach.md) rows from the earlier JP controller checks | 32 | 32 | 4 | 2 | 0 |
| Calculator continuations from 402,571 [archived starts](return_bank.h) | 217,819 | 213,343 | 54,781 | 32,186 | 0 |

The closest high and fast drop in the JP lists is 640.974 horizontal units from (2178.428711, −2102.978516) and faces +7978. The nearest such calculator drop is 583.390 units away at +292.711212 and yaw +4364. Both are headed east and uphill. These are distances to a supplied air state, not to the landing. The larger check follows uninterrupted first-person deceleration through sample 3795 while the preceding speed magnitude is at least 240. It stops at an unsupported step or first drop. A different action before that point or a subsequent turn could change the outcome. No new controller replay was performed.

## Reproduce

From the PSS proof directory in Ubuntu-24.04 with the existing static surface file in the workspace, run the following.

```bash
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/pin_touchdown.cpp -o build/pin_touchdown
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_touchdown")
```

The prefix comparison also needs the archived controller starts and the earlier `rory-approach/replay` log in the local PSS build tree.

```bash
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/pin_prefix.cpp -o build/pin_prefix
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_prefix" "$p/instrumentation/fast-reset/pinReturn.pads")
```
