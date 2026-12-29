# Landing a little farther inside Rory’s corner

**Four units east and four downhill change which quarter leaves the road.** From the [Approach B](../../docs/pin-last-wall.md) coordinates, fast departures in the first quarter tend to start too far west. From X 1464, Z −2786, Mario can catch both walls on the first quarter, move back inside the road, and fly off on the second. The [static calculator](pin_air_tail.cpp) gets him within **0.545 horizontal units** of the box center after the rebound.

This test starts with a supplied freefall landing on 1220. It uses the ordinary slide cancellation on landing, so no braking or B press is required. The landing has speed +301.6285400390625, facing −24368 and an extra **+10** sideways component from the final airborne stick. Stored slide yaw and facing are assumed equal here. With inherited A the model applies ordinary gravity on ascent.

## The intended directions

The first stick aims relative to **stored slide yaw**. Each later one aims relative to **current facing** on that update. All have full magnitude. These specify directions inside the calculator, before camera conversion. There is no emulator run or object simulation in this test.

| Updates | Relative yaw | Result |
|---|---:|---|
| 0 | +8192 | Radius 50 hits 894 and 1050 on quarter one. Radii 24 and 50 both hit 894 on quarter two. Takeoff at (1448.59839, −1940.01123, −2760), +300.660400 and yaw −23856. |
| 1–28 | +15488 | Turn across the slide. |
| 29–40 | +11520 | Bounce on 1585 at (−6819, −4152.04053, −529.47229), +258.356445, yaw −4052 and vertical velocity +37.5. |
| 41–56 | +7680 | Clearance reaches 500.760742 over 778. |
| 57–65 | +3072 | Freefall to (−6385.27344, −4414.54053, 5769.52930), yaw +1447. |
| 66 | Z | Begin a ground pound. The third upward movement would give vertical overlap with the box. |

The last test uses the macro position (−6385, −4200, 5770), Mario's 37-unit radius and 160-unit height, and a doubled box radius of 80 with a 10-unit downward offset. Three rises of 20, 18 and 16 put the top of Mario's hitbox at Y −4200.54. Its horizontal distance to the center is 0.544362. This is a geometric test only. Object updates, collision slots, star spawning, collecting the star and getting to the initial state from normal entry remain separate.

## How sensitive is it?

For each row the calculator tests 50,624 schedules. They vary launch yaw +4096…+18432 by 128, first turn +15040…+16000 by 128, switch updates 26…32 inclusive and second turn +9472…+13312 by 512. They keep the +7680 and +3072 ending. The test requires the 1585 bounce precisely on update 40 and freefall on 57.

| Landing X, Z | Sideways speed | Airborne | Scheduled bounce | Scheduled freefall | Box overlap |
|---|---:|---:|---:|---:|---:|
| 1460, −2782 | 0 | 50,624 | 8,201 | 0 | 0 |
| 1460, −2782 | +10 | 50,624 | 9,352 | 0 | 0 |
| 1464, −2786 | 0 | 30,016 | 20,783 | 0 | 0 |
| 1464, −2786 | +10 | 50,624 | 13,333 | 58 | 52 |

With the listed directions and +10 sideways, 1,808 of 263,169 landings in X 1460…1464 and Z −2786…−2782 by 1/128 give geometric contact. The closest to Approach B is X 1463.125, Z −2785.8828125 at distance 4.98416. Varying the final freefall and first slide directions by 64 units and then checking shifts in sixteenths for combinations working at (1464, −2786) gives a closer example at (1462.25, −2784.9375), distance 3.70019. It requires +4.659765 sideways from relative +5056, slide +8256 and the same later directions. Only the supplied landing was checked for this last candidate. Neither number is a continuous minimum.

For another sensitivity check, fix the camera at each possible yaw throughout the line. Round every target direction to a nearest full-magnitude raw stick after processing the stick dead zone. 55,468 of 65,536 such constant camera choices still give geometric contact. A real moving camera is outside this test.

## A wider turn search at the exact position

I also let the stick turn three different ways before the rebound at update 40. The seeded search kept +7680 after the rebound. In 180,000 samples with +10 sideways, 13,940 reached the scheduled bounce. The best gap at +56 among the continuing lines was 496.324219. With no sideways component, 8,621 of 180,000 reached the bounce and the best gap was 494.179688. The game requires more than 500. Different schedules remain open.

The [separate JP checks](../../docs/pin-landing.md) verify a real pickup from the supplied shifted flight. The fixed inputs missed at the closer (1463.125, −2785.8828125) prediction. The static directions and moving-camera replay should be kept separate.

## Reproduction

From the proof directory with the existing mesh data, run the static calculator.

```bash
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/pin_air_tail.cpp -o build/pin_air_tail
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_air_tail")
```
